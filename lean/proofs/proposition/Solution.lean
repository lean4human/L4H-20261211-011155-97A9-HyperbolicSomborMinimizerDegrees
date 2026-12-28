import Target
import MinimumDegree

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n ℓ hℓ hn G hc hr hm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ℓ ≠ 0 by omega)
  have hd := HSO.minimum G hc (r:=r) hr (by omega) (by omega) hm
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image Finset.univ (fun x => G.degree x) hne
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ (fun x => G.degree x) hne
  exact ⟨u,w,fun v => ⟨hu v (Finset.mem_univ _),hw v (Finset.mem_univ _)⟩,hd u,hd w⟩
