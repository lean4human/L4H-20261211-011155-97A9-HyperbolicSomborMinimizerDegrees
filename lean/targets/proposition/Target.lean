import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let hso (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
    Finset.sum G.edgeFinset fun e =>
      Sym2.lift ⟨
        (fun u v => Real.sqrt ((G.degree u : ℝ)^2 + (G.degree v : ℝ)^2) /
          min (G.degree u : ℝ) (G.degree v : ℝ)),
        (fun u v => by dsimp; rw [add_comm, min_comm])⟩ e
  let cyclomaticNumber (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
    sInf {k : ℕ | ∃ removed : Finset (Sym2 (Fin n)),
      removed ⊆ G.edgeFinset ∧ removed.card = k ∧ (G.deleteEdges removed).IsAcyclic}
  exact
    ∀ (n ℓ : ℕ), 2 ≤ ℓ → n > 5 * (ℓ - 1) →
      ∀ (G : SimpleGraph (Fin n)),
        G.Connected → cyclomaticNumber n G = ℓ →
        (∀ (H : SimpleGraph (Fin n)),
          H.Connected → cyclomaticNumber n H = ℓ → hso n G ≤ hso n H) →
        ∃ u w : Fin n,
          (∀ v : Fin n, G.degree u ≤ G.degree v ∧ G.degree v ≤ G.degree w) ∧
          (G.degree u = 2 ∨ G.degree u = 3) ∧ (G.degree w = 2 ∨ G.degree w = 3)
