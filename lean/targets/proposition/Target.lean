import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V),
    Function.Injective (Function.uncurry v) → (∀ s σ, v s σ ≠ v₀) →
    ∀ n d : ℕ, 1 ≤ n → d < n →
      let complexAt : ℕ → Finset (Finset V) :=
        Nat.rec (motive := fun _ => Finset (Finset V)) {{v₀}}
          (fun s previous =>
            previous ∪ previous.biUnion (fun σ =>
              σ.powerset.image (fun β => insert (v (s + 1) σ) β)))
      let complex := complexAt n
      let faces := complex.filter (fun τ => τ.card = d + 1)
      let upperDegree (τ : Finset V) : ℕ :=
        (complex.filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + 1)).card
      ∃ maximum : ℕ,
        (∃ τ ∈ faces, upperDegree τ = maximum) ∧
        (∀ τ ∈ faces, upperDegree τ ≤ maximum) ∧
        (faces.filter (fun τ => upperDegree τ = maximum)).card = d + 2
