import Mathlib
open Finset SimpleGraph
namespace HSO
noncomputable section
open scoped Classical
variable {n : ℕ}
def cyc (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ removed : Finset (Sym2 (Fin n)),
      removed ⊆ G.edgeFinset ∧ removed.card = k ∧ (G.deleteEdges removed).IsAcyclic}
lemma rank_eq (G : SimpleGraph (Fin n)) (hc : G.Connected) :
    G.edgeFinset.card + 1 = n + cyc G := by
  obtain ⟨T,hle,ht⟩ := hc.exists_isTree_le
  have size := ht.card_edgeFinset
  rw [Fintype.card_fin] at size
  let s := G.edgeFinset \ T.edgeFinset
  have hs : G.deleteEdges s = T := by
    convert deleteEdges_sdiff_eq_of_le hle using 1
    simp [s]
  have hex : ∃ k : ℕ, ∃ removed : Finset (Sym2 (Fin n)),
      removed ⊆ G.edgeFinset ∧ removed.card = k ∧ (G.deleteEdges removed).IsAcyclic :=
    ⟨_,s,sdiff_subset,rfl,hs.symm ▸ ht.isAcyclic⟩
  have hmin : cyc G ≤ s.card := Nat.sInf_le (show s.card ∈
    {k : ℕ | ∃ removed : Finset (Sym2 (Fin n)),
      removed ⊆ G.edgeFinset ∧ removed.card = k ∧ (G.deleteEdges removed).IsAcyclic} from
        ⟨s,sdiff_subset,rfl,by rw [hs]; exact ht.isAcyclic⟩)
  dsimp [s] at hmin
  rw [card_sdiff_of_subset (edgeFinset_mono hle)] at hmin
  obtain ⟨r,hr,he,ha⟩ := Nat.sInf_mem (show {k : ℕ | ∃ removed : Finset (Sym2 (Fin n)),
      removed ⊆ G.edgeFinset ∧ removed.card = k ∧ (G.deleteEdges removed).IsAcyclic}.Nonempty from hex)
  change r.card = cyc G at he
  obtain ⟨U,hu,_,hU⟩ := hc.exists_isTree_le_of_le_of_isAcyclic (G.deleteEdges_le _) ha
  have hcard := card_le_card (edgeFinset_mono hu)
  rw [edgeFinset_deleteEdges,card_sdiff_of_subset hr] at hcard
  have hsize := hU.card_edgeFinset
  rw [Fintype.card_fin] at hsize
  have := card_le_card (edgeFinset_mono hle)
  omega
end
end HSO

open Finset SimpleGraph
namespace HSO
noncomputable section
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
def endsIn (e : Sym2 (Fin n)) := (S.filter fun v => v ∈ e).card
def cut := G.edgeFinset.filter fun e => endsIn S e = 1
def inside := G.edgeFinset.filter fun e => endsIn S e = 2

lemma ends_pair {x y : Fin n} (h : x ≠ y) :
    endsIn S s(x,y) = (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  have he : (S.filter fun v => v ∈ s(x,y)) = ({x,y} : Finset (Fin n)).filter (· ∈ S) := by
    ext v
    simp [and_comm]
  unfold endsIn
  rw [he]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [filter_insert,filter_singleton,hx,hy,h]

lemma volume :
    ∑ x ∈ S, G.degree x = (cut G S).card + 2*(inside G S).card := by
  calc
    _ = ∑ e ∈ G.edgeFinset, endsIn S e := by
      simp only [endsIn,← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,
        card_filter]
      rw [sum_comm]
    _ = _ := by
      unfold cut inside
      rw [card_filter,card_filter,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have h := (mem_edgeFinset.mp he).ne
        rw [ends_pair S h]
        split_ifs <;> omega

lemma capacity :
    2*(inside G S).card ≤ S.card*(S.card-1) := by
  let H := G.induce (S : Set (Fin n))
  have hi : (inside G S).card ≤ H.edgeFinset.card := by
    let f := Sym2.map (Subtype.val : ↥(S : Set (Fin n)) → Fin n)
    apply le_trans _ (card_image_le (f:=f) (s:=H.edgeFinset))
    apply card_le_card
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨he,hk⟩ := mem_filter.mp he
      have h := mem_edgeFinset.mp he
      rw [ends_pair S h.ne] at hk
      have hx : x ∈ S := by split_ifs at hk <;> simp_all
      have hy : y ∈ S := by split_ifs at hk <;> simp_all
      exact mem_image.mpr ⟨s(⟨x,hx⟩,⟨y,hy⟩),mem_edgeFinset.mpr h,rfl⟩
  have hc := hi.trans H.card_edgeFinset_le_card_choose_two
  change (inside G S).card ≤ (Fintype.card ↥S).choose 2 at hc
  rw [Fintype.card_coe,Nat.choose_two_right] at hc
  omega
end
end HSO

namespace HSO
noncomputable section
open Real
def d : ℝ := √13 / 2 - √2
def cost (x y : ℕ) : ℝ := √((x:ℝ)^2+(y:ℝ)^2) / min (x:ℝ) (y:ℝ) - √2

lemma costs : 0 < d ∧ 2*d < cost 1 2 ∧ 4*d < cost 1 3 := by
  norm_num [cost,d]
  have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (c : a^2 < b^2) : a < b := by nlinarith
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₅ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h₁₀ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have h₁₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have a := h (141/100) (√2) (by norm_num) (by positivity) (by linarith)
  have b := h (223/100) (√5) (by norm_num) (by positivity) (by linarith)
  have c := h (316/100) (√10) (by norm_num) (by positivity) (by linarith)
  have e := h (√13) (361/100) (by positivity) (by norm_num) (by linarith)
  have f := h (2*√2) (√13) (by positivity) (by positivity) (by nlinarith)
  exact ⟨by linarith,by linarith,by linarith⟩

lemma swap (x y : ℕ) : cost x y = cost y x := by unfold cost; rw [add_comm,min_comm]

lemma base {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ cost x y := by
  unfold cost
  rw [sub_nonneg,le_div_iff₀ (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have a : (min (x:ℝ) y)^2 ≤ (x:ℝ)^2 := pow_le_pow_left₀ (by positivity) (min_le_left _ _) _
  have b : (min (x:ℝ) y)^2 ≤ (y:ℝ)^2 := pow_le_pow_left₀ (by positivity) (min_le_right _ _) _
  linarith

lemma strict {x y : ℕ} (hx : 0 < x) (h : x < y) : 0 < cost x y := by
  have h' : (x:ℝ) < y := by exact_mod_cast h
  unfold cost
  rw [min_eq_left h'.le,sub_pos,lt_div_iff₀ (by positivity),Real.lt_sqrt (by positivity),
      mul_pow,Real.sq_sqrt (by norm_num)]
  nlinarith

lemma cross {x y : ℕ} (hx : 0 < x) (hl : x ≤ 2) (hy : 3 ≤ y) : d ≤ cost x y := by
  have h' : (x:ℝ) ≤ y := by exact_mod_cast (show x ≤ y by omega)
  unfold d cost
  rw [min_eq_left h',sub_le_sub_iff_right,le_div_iff₀ (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
  have a : (x:ℝ) ≤ 2 := by exact_mod_cast hl
  have b : (3:ℝ) ≤ y := by exact_mod_cast hy
  nlinarith
end
end HSO

namespace HSO
noncomputable section
open Finset SimpleGraph Real
open scoped Classical
lemma leaf_cost {y : ℕ} (h : 2 ≤ y) : 2*d < cost 1 y := by
  apply costs.2.1.trans_le
  have h' : (2:ℝ) ≤ y := by exact_mod_cast h
  unfold cost
  rw [min_eq_left (by norm_num : ((1:ℕ):ℝ) ≤ ((2:ℕ):ℝ)),min_eq_left (by push_cast; linarith : ((1:ℕ):ℝ) ≤ y)]
  gcongr
lemma big_cost {y : ℕ} (h : 4 ≤ y) : 2*d < cost 2 y := by
  apply costs.2.1.trans_le
  have h' : (4:ℝ) ≤ y := by exact_mod_cast h
  unfold cost
  norm_num [min_eq_left (show (2:ℝ) ≤ y by linarith)]
  rw [le_div_iff₀ (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  nlinarith

lemma diag {x : ℕ} (h : 0 < x) : cost x x = 0 := by
  have h' : (0:ℝ) < x := by exact_mod_cast h
  unfold cost
  rw [min_self,sub_eq_zero,div_eq_iff h'.ne',← two_mul,Real.sqrt_mul (by norm_num),Real.sqrt_sq h'.le]

lemma exact23 : cost 2 3 = d := by norm_num [cost,d]

variable {n : ℕ} (G : SimpleGraph (Fin n))
def extra : Sym2 (Fin n) → ℝ := Sym2.lift
  ⟨fun x y => cost (G.degree x) (G.degree y),fun _ _ => swap _ _⟩

lemma nonneg {e} (he : e ∈ G.edgeFinset) : 0 ≤ extra G e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := mem_edgeFinset.mp he
    exact base ((G.degree_pos_iff_exists_adj x).mpr ⟨_,h⟩) ((G.degree_pos_iff_exists_adj y).mpr ⟨_,h.symm⟩)
end
end HSO

open Finset SimpleGraph
namespace HSO
noncomputable section
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))
def high := univ.filter fun v => 3 ≤ G.degree v
def leaves := univ.filter fun v => G.degree v = 1

lemma balance (hc : G.Connected) (hn : 2 ≤ n) {r : ℕ} (hr : cyc G = r+1) :
    (∑ v ∈ high G, G.degree v) = 2*(high G).card + 2*r + (leaves G).card := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have h : (∑ v, G.degree v) + (leaves G).card + 2*(high G).card =
      (∑ _ : Fin n, 2) + ∑ v ∈ high G, G.degree v := by
    unfold leaves high
    rw [card_filter,card_filter,mul_sum,← sum_add_distrib,← sum_add_distrib,
      sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have := (G.degree_pos_iff_exists_adj v).mpr (hc.preconnected.exists_adj_of_nontrivial v)
    split_ifs <;> omega
  have he := rank_eq G hc
  rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

lemma cut_pos (hc : G.Connected) (S : Finset (Fin n)) (a : S.Nonempty) (b : S.card < n) :
    0 < (cut G S).card := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin n)).card by simpa)
  obtain ⟨p⟩ := hc x y
  obtain ⟨e,_,h₁,h₂⟩ := p.exists_boundary_dart (S : Set (Fin n)) hx hy
  apply card_pos.mpr
  refine ⟨e.edge,mem_filter.mpr ⟨mem_edgeFinset.mpr e.adj,?_⟩⟩
  change e.fst ∈ S at h₁
  change e.snd ∉ S at h₂
  change endsIn S s(e.fst,e.snd) = _
  rw [ends_pair S e.adj.ne]
  simp [h₁,h₂]

lemma boundary (hc : G.Connected) (hn : 2 ≤ n) {r : ℕ} (hr : cyc G = r+1)
    (hr' : 1 ≤ r) (h : 5*r < n) (hz : (leaves G).card = 0) :
    2 ≤ (cut G (high G)).card := by
  have he := balance G hc hn hr
  have hlo : 3*(high G).card ≤ ∑ v ∈ high G, G.degree v := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hne : (high G).Nonempty := by
    by_contra! hx
    simp [hx] at he
    omega
  have := cut_pos G hc _ hne (by omega)
  have := volume G (high G)
  omega
lemma no_pair (hc : G.Connected) (hn : 3 ≤ n) {x y : Fin n} (h : G.Adj x y)
    (hx : G.degree x = 1) (hy : G.degree y = 1) : False := by
  let S : Finset (Fin n) := {x,y}
  have hp := cut_pos G hc S (by simp [S]) (by simpa [S,h.ne])
  have hi : 0 < (inside G S).card := by
    apply card_pos.mpr
    refine ⟨s(x,y),mem_filter.mpr ⟨mem_edgeFinset.mpr h,?_⟩⟩
    rw [ends_pair S h.ne]
    simp [S]
  have hv := volume G S
  rw [show (∑ v ∈ S, G.degree v) = 2 by simp [S,h.ne,hx,hy]] at hv
  omega

lemma leaf_count (hc : G.Connected) (hn : 3 ≤ n) :
    (cut G (leaves G)).card = (leaves G).card := by
  have he : inside G (leaves G) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨he,hk⟩ := mem_filter.mp he
      have h := mem_edgeFinset.mp he
      rw [ends_pair _ h.ne] at hk
      simp only [leaves,mem_filter,mem_univ,true_and] at hk
      split_ifs at hk with hx hy <;> first | omega | exact no_pair G hc hn h hx hy
  have hv := volume G (leaves G)
  rw [he,card_empty,mul_zero,add_zero] at hv
  rw [← hv,sum_congr rfl (show ∀ v ∈ leaves G, G.degree v = 1 from
    fun _ h => (mem_filter.mp h).2)]
  simp
end
end HSO

namespace HSO
noncomputable section
open Finset SimpleGraph Real
open scoped Classical
def fee (x y : ℕ) : ℝ :=
  (if (if 3 ≤ x then 1 else 0) + (if 3 ≤ y then 1 else 0) = (1:ℕ) then d else 0) +
  (if (if x = 1 then 1 else 0) + (if y = 1 then 1 else 0) = (1:ℕ) then 2*d else 0)

lemma fee_lt {x y : ℕ} (hx : 0 < x) (h : x < y) (hb : x = 1 ∨ 4 ≤ y) :
    fee x y < cost x y := by
  have hd := costs.1
  by_cases h₁ : x = 1
  · subst x
    by_cases h₂ : y = 2
    · subst y
      simpa [fee] using costs.2.1
    have h₃ : 3 ≤ y := by omega
    have hh : cost 1 3 ≤ cost 1 y := by
      have h' : (3:ℝ) ≤ y := by exact_mod_cast h₃
      unfold cost
      rw [min_eq_left (by norm_num : ((1:ℕ):ℝ) ≤ ((3:ℕ):ℝ)),min_eq_left (by push_cast; linarith : ((1:ℕ):ℝ) ≤ y)]
      gcongr
    simp [fee,h₃,show y ≠ 1 by omega]
    linarith [costs.2.2]
  have h₄ : 4 ≤ y := by omega
  by_cases h₂ : x = 2
  · subst x
    simp [fee,show 3 ≤ y by omega,show y ≠ 1 by omega]
    linarith [big_cost h₄]
  simpa [fee,show 3 ≤ x by omega,show 3 ≤ y by omega,h₁,show y ≠ 1 by omega] using strict hx h

lemma fee_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : fee x y ≤ cost x y := by
  wlog h : x ≤ y generalizing x y
  · rw [swap,show fee x y = fee y x by unfold fee; rw [add_comm (if 3 ≤ x then 1 else 0),add_comm (if x = 1 then 1 else 0)]]
    exact this hy hx (by omega)
  by_cases he : x = y
  · subst y
    rw [diag hx]
    unfold fee
    split_ifs <;> first | omega | norm_num
  by_cases hb : x = 1 ∨ 4 ≤ y
  · exact (fee_lt hx (by omega : x < y) hb).le
  obtain ⟨rfl,rfl⟩ : x = 2 ∧ y = 3 := by omega
  simp [fee,exact23]

variable {n : ℕ} (G : SimpleGraph (Fin n))
def tariff (e : Sym2 (Fin n)) : ℝ :=
  (if endsIn (high G) e = 1 then d else 0) +
  (if endsIn (leaves G) e = 1 then 2*d else 0)

lemma tariff_pair {x y : Fin n} (h : x ≠ y) :
    tariff G s(x,y) = fee (G.degree x) (G.degree y) := by
  simp [tariff,ends_pair _ h,high,leaves,fee]

lemma lower {e} (he : e ∈ G.edgeFinset) : tariff G e ≤ extra G e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := mem_edgeFinset.mp he
    rw [tariff_pair G h.ne]
    exact fee_le ((G.degree_pos_iff_exists_adj x).mpr ⟨_,h⟩)
      ((G.degree_pos_iff_exists_adj y).mpr ⟨_,h.symm⟩)

lemma fee_total (hc : G.Connected) (hn : 3 ≤ n) :
    ∑ e ∈ G.edgeFinset, tariff G e =
      ((cut G (high G)).card + 2*((leaves G).card:ℝ))*d := by
  unfold tariff
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  change ((cut G (high G)).card:ℝ)*d + ((cut G (leaves G)).card:ℝ)*(2*d) = _
  rw [leaf_count G hc hn]
  ring
end
end HSO

namespace HSO
noncomputable section
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

lemma required (hc : G.Connected) {r : ℕ} (hr : cyc G = r+1)
    (hr' : 1 ≤ r) (h : 5*r < n) :
    (if r = 1 then 4 else 2) ≤ (cut G (high G)).card + 2*(leaves G).card := by
  have hn : 2 ≤ n := by omega
  by_cases he : r = 1
  · subst r
    simp only [ite_true]
    have ha := balance G hc hn hr
    have hb := volume G (high G)
    have hc' := capacity G (high G)
    have hd : 3*(high G).card ≤ ∑ v ∈ high G, G.degree v := by
      rw [mul_comm,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => (mem_filter.mp hi).2
    have hp : 0 < (high G).card := by
      by_contra! hx
      have he := card_eq_zero.mp (show (high G).card = 0 by omega)
      rw [he,sum_empty] at ha
      omega
    by_cases hz : 2 ≤ (leaves G).card
    · omega
    have hh : (high G).card ≤ 3 := by omega
    by_cases hz0 : (leaves G).card = 0
    · have h2 : (high G).card ≤ 2 := by omega
      have hmul := Nat.mul_le_mul h2 (show (high G).card - 1 ≤ 1 by omega)
      have hmul2 := Nat.mul_le_mul_left (high G).card (show (high G).card - 1 ≤ 1 by omega)
      omega
    · have hmul := Nat.mul_le_mul_left (high G).card (show (high G).card - 1 ≤ 2 by omega)
      omega
  rw [ite_eq_right he]
  by_cases hz : (leaves G).card = 0
  · have := boundary G hc hn hr hr' h hz
    omega
  omega

def limitCost (r : ℕ) : ℝ := ((if r = 1 then 4 else 2 : ℕ):ℝ) * d
lemma enough (hc : G.Connected) {r : ℕ} (hr : cyc G = r+1)
    (hr' : 1 ≤ r) (h : 5*r < n) :
    limitCost r ≤ ∑ e ∈ G.edgeFinset, tariff G e := by
  rw [fee_total G hc (by omega)]
  apply mul_le_mul_of_nonneg_right _ costs.1.le
  exact_mod_cast required G hc hr hr' h

lemma forbidden (hc : G.Connected) {r : ℕ} (hr : cyc G = r+1)
    (hr' : 1 ≤ r) (h : 5*r < n)
    (hu : ∑ e ∈ G.edgeFinset, extra G e ≤ limitCost r)
    {x y : Fin n} (ha : G.Adj x y) (hlt : G.degree x < G.degree y)
    (hb : G.degree x = 1 ∨ 4 ≤ G.degree y) : False := by
  have hpos := (G.degree_pos_iff_exists_adj x).mpr ⟨y,ha⟩
  apply (not_lt_of_ge (hu.trans (enough G hc hr hr' h)))
  apply sum_lt_sum (fun _ he => lower G he)
  refine ⟨s(x,y),mem_edgeFinset.mpr ha,?_⟩
  rw [tariff_pair G ha.ne]
  exact fee_lt hpos hlt hb

lemma degrees (hc : G.Connected) {r : ℕ} (hr : cyc G = r+1)
    (hr' : 1 ≤ r) (h : 5*r < n)
    (hu : ∑ e ∈ G.edgeFinset, extra G e ≤ limitCost r)
    (v : Fin n) : G.degree v = 2 ∨ G.degree v = 3 := by
  have hn : 3 ≤ n := by omega
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨u,ha⟩ := hc.preconnected.exists_adj_of_nontrivial v
  have hv := (G.degree_pos_iff_exists_adj v).mpr ⟨u,ha⟩
  have hv' := (G.degree_pos_iff_exists_adj u).mpr ⟨v,ha.symm⟩
  by_cases hz : G.degree v = 1
  · have hneq : G.degree u ≠ 1 := no_pair G hc hn ha hz
    exact (forbidden G hc hr hr' h hu (x:=v) (y:=u) ha (by omega) (.inl hz)).elim
  have hw : ∃ w, G.degree w < 4 := by
    by_contra! hh
    have hsum := sum_le_sum (s:=univ) (fun i _ => hh i)
    rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hsum
    have := rank_eq G hc
    omega
  obtain ⟨w,hw⟩ := hw
  by_contra! hb
  obtain ⟨p⟩ := hc w v
  obtain ⟨e,_,h₁,h₂⟩ := p.exists_boundary_dart {i | G.degree i < 4} hw (by
    change ¬G.degree v < 4
    omega)
  change G.degree e.fst < 4 at h₁
  change ¬G.degree e.snd < 4 at h₂
  exact forbidden G hc hr hr' h hu e.adj (by omega) (.inr (by omega))
end
end HSO

open Finset SimpleGraph
namespace HSO
noncomputable section
open scoped Classical
variable {n : ℕ}

def model (n r : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x.val+1=y.val ∨ y.val+1=x.val ∨
    (x.val=0 ∧ y.val+1=n ∧ 1<n) ∨ (y.val=0 ∧ x.val+1=n ∧ 1<n) ∨
    (x.val<r ∧ x.val+max 2 r=y.val) ∨ (y.val<r ∧ y.val+max 2 r=x.val)
  symm := ⟨by intros; tauto⟩
  loopless := ⟨by intro x; by_cases h : n = 1 <;> omega⟩

lemma connected {r : ℕ} (hn : 0 < n) : (model n r).Connected := by
  apply (connected_pathGraph.mpr hn.ne').mono
  intro x y h
  rcases pathGraph_adj.mp h with h|h
  · exact .inl h
  · exact .inr (.inl h)

def hot (r x : ℕ) : Prop := x < r ∨ (max 2 r ≤ x ∧ x < max 2 r + r)

lemma model_degree {r : ℕ} (hr : 1 ≤ r) (hn : 5*r < n) (x : Fin n) :
    (model n r).degree x = if hot r x then 3 else 2 := by
  let prev : Fin n := ⟨if x.val=0 then n-1 else x.val-1, by split <;> omega⟩
  let next : Fin n := ⟨if x.val+1=n then 0 else x.val+1, by split <;> omega⟩
  have hp : prev.val = (if x.val=0 then n-1 else x.val-1) := rfl
  have ht : next.val = (if x.val+1=n then 0 else x.val+1) := rfl
  have hne : prev ≠ next := by intro he; have := congrArg Fin.val he; rw [hp,ht] at this; split_ifs at this <;> omega
  rw [← card_neighborFinset_eq_degree]
  split_ifs with h
  · unfold hot at h
    let mate : Fin n := ⟨if x.val < r then x.val+max 2 r else x.val-max 2 r, by split <;> omega⟩
    have hm : mate.val = (if x.val < r then x.val+max 2 r else x.val-max 2 r) := rfl
    have he : (model n r).neighborFinset x = {mate,prev,next} := by
      ext y
      rw [mem_neighborFinset]; simp only [model,mem_insert,mem_singleton,Fin.ext_iff,hm,hp,ht]
      split_ifs <;> omega
    have ha : mate ≠ prev := by intro he; have := congrArg Fin.val he; rw [hm,hp] at this; split_ifs at this <;> omega
    have hb : mate ≠ next := by intro he; have := congrArg Fin.val he; rw [hm,ht] at this; split_ifs at this <;> omega
    rw [he]
    simp [ha,hb,hne]
  · unfold hot at h
    have he : (model n r).neighborFinset x = {prev,next} := by
      ext y
      rw [mem_neighborFinset]; simp only [model,mem_insert,mem_singleton,Fin.ext_iff,hp,ht]
      split_ifs <;> omega
    rw [he,card_pair hne]
end
end HSO

namespace HSO
noncomputable section
open Finset SimpleGraph
open scoped Classical
variable {n r : ℕ}

lemma hot_count (hr : 1 ≤ r) (hn : 5*r < n) :
    (univ.filter (fun x : Fin n => hot r x.val)).card = 2*r := by
  let I := Ico 0 r ∪ Ico (max 2 r) (max 2 r+r)
  have hd : Disjoint (Ico 0 r) (Ico (max 2 r) (max 2 r+r)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_Ico] at hx hy
    omega
  have hc : I.card = 2*r := by
    unfold I
    rw [card_union_of_disjoint hd,Nat.card_Ico,Nat.card_Ico]
    omega
  rw [← hc]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    simpa [I,hot] using hx
  · intro _ _ _ _ h
    exact Fin.ext h
  · intro x hx
    simp only [I,mem_union,mem_Ico] at hx
    refine ⟨⟨x,by omega⟩,?_,rfl⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change hot r x
    unfold hot
    omega

lemma model_rank (hr : 1 ≤ r) (hn : 5*r < n) : cyc (model n r) = r+1 := by
  have hs := (model n r).sum_degrees_eq_twice_card_edges
  have he := rank_eq (model n r) (connected (by omega))
  have h : ∑ v, (model n r).degree v = 2*n+2*r := by
    calc
      _ = ∑ v : Fin n, (2 + if hot r v then 1 else 0) := by
        apply sum_congr rfl
        intro x _
        rw [model_degree hr hn]
        split <;> norm_num
      _ = _ := by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← card_filter,
          hot_count hr hn,mul_comm n]
  omega
end
end HSO

namespace HSO
noncomputable section
open Finset SimpleGraph
open scoped Classical
variable {n r : ℕ}

def frame (hr : 1 ≤ r) (hn : 5*r < n) : Finset (Sym2 (Fin n)) :=
  if r = 1 then
    {s(⟨0,by omega⟩,⟨1,by omega⟩),s(⟨1,by omega⟩,⟨2,by omega⟩),
     s(⟨2,by omega⟩,⟨3,by omega⟩),s(⟨0,by omega⟩,⟨n-1,by omega⟩)}
  else
    {s(⟨0,by omega⟩,⟨n-1,by omega⟩),s(⟨2*r-1,by omega⟩,⟨2*r,by omega⟩)}

lemma frame_size (hr : 1 ≤ r) (hn : 5*r < n) :
    (frame hr hn).card ≤ if r = 1 then 4 else 2 := by
  unfold frame
  split
  · exact card_le_four
  · exact card_le_two

lemma in_frame (hr : 1 ≤ r) (hn : 5*r < n) {x y : Fin n}
    (ha : (model n r).Adj x y) (hx : hot r x) (hy : ¬hot r y) :
    s(x,y) ∈ frame hr hn := by
  change x.val+1=y.val ∨ y.val+1=x.val ∨
    (x.val=0 ∧ y.val+1=n ∧ 1<n) ∨ (y.val=0 ∧ x.val+1=n ∧ 1<n) ∨
    (x.val<r ∧ x.val+max 2 r=y.val) ∨ (y.val<r ∧ y.val+max 2 r=x.val) at ha
  unfold hot at hx hy
  unfold frame
  split <;> simp only [mem_insert,mem_singleton,Sym2.eq_iff,Fin.ext_iff] <;> omega

lemma model_cost (hr : 1 ≤ r) (hn : 5*r < n) :
    ∑ e ∈ (model n r).edgeFinset, extra (model n r) e ≤ limitCost r := by
  let G := model n r
  have h : ∀ e ∈ G.edgeFinset, extra G e ≤ if e ∈ frame hr hn then d else 0 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have ha := mem_edgeFinset.mp he
      change cost ((model n r).degree x) ((model n r).degree y) ≤ _
      rw [model_degree hr hn,model_degree hr hn]
      have hd := costs.1
      by_cases hx : hot r x
      · by_cases hy : hot r y
        · rw [ite_eq_left hx,ite_eq_left hy,diag (by decide)]
          split <;> linarith
        rw [ite_eq_left hx,ite_eq_right hy,swap,exact23,ite_eq_left (in_frame hr hn ha hx hy)]
      by_cases hy : hot r y
      · have hf := in_frame hr hn ha.symm hy hx
        rw [Sym2.eq_swap] at hf
        rw [ite_eq_right hx,ite_eq_left hy,exact23,ite_eq_left hf]
      rw [ite_eq_right hx,ite_eq_right hy,diag (by decide)]
      split <;> linarith
  apply le_trans (sum_le_sum h)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ costs.1.le
  exact_mod_cast (card_le_card (show G.edgeFinset.filter (· ∈ frame hr hn) ⊆ frame hr hn
    from fun _ he => (mem_filter.mp he).2)).trans (frame_size hr hn)
end
end HSO

namespace HSO
noncomputable section
open Finset SimpleGraph Real
open scoped Classical
variable {n : ℕ}

def hso (G : SimpleGraph (Fin n)) : ℝ :=
    Finset.sum G.edgeFinset fun e =>
      Sym2.lift ⟨
        (fun u v => Real.sqrt ((G.degree u : ℝ)^2 + (G.degree v : ℝ)^2) /
          min (G.degree u : ℝ) (G.degree v : ℝ)),
        (fun u v => by dsimp; rw [add_comm, min_comm])⟩ e

lemma account (G : SimpleGraph (Fin n)) :
    ∑ e ∈ G.edgeFinset, extra G e = hso G - G.edgeFinset.card * √2 := by
  unfold hso
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | _ x y => rfl

theorem minimum (G : SimpleGraph (Fin n)) (hc : G.Connected) {r : ℕ}
    (hr : cyc G = r+1) (hr' : 1 ≤ r) (h : 5*r < n)
    (hmin : ∀ H : SimpleGraph (Fin n), H.Connected → cyc H = r+1 → hso G ≤ hso H) :
    ∀ x, G.degree x = 2 ∨ G.degree x = 3 := by
  have hc' : (model n r).Connected := connected (by omega)
  have he : G.edgeFinset.card = (model n r).edgeFinset.card := by
    have ha := rank_eq G hc
    have hb := rank_eq (model n r) hc'
    rw [model_rank hr' h] at hb
    omega
  apply degrees G hc hr hr' h
  apply le_trans _ (model_cost hr' h)
  rw [account,account,he]
  exact sub_le_sub (hmin _ hc' (model_rank hr' h)) le_rfl

end
end HSO
