import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop := by
  classical
  exact ∀ (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d),
    letI : NeZero d := NeZero.of_pos (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hd)
    let first : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hn⟩
    ∀ (a q : Fin n → ℕ),
      (∀ k, 0 < a k) →
      (∀ k, 0 < q k ∧ q k ≤ d) →
      let InputBasis := (k : Fin n) → Fin (a k)
      let OutputBasis := (k : Fin n) → Fin (q k)
      let Label := Fin n → ZMod d
      ∀ (ρ : Matrix InputBasis InputBasis ℂ)
        (M : Label → Matrix OutputBasis OutputBasis ℂ)
        (krausCount : Fin n → ZMod d → ZMod d → ℕ)
        (K : (k : Fin n) → (u v : ZMod d) →
          Fin (krausCount k u v) → Matrix (Fin (q k)) (Fin (a k)) ℂ),
        ρ.PosSemidef →
        Matrix.trace ρ = 1 →
        (∀ b, (M b).PosSemidef) →
        (∑ b, M b) = 1 →
        (∀ k u v, (∑ j, (K k u v j).conjTranspose * K k u v j) = 1) →
        let winningOutcome : Label → Label → Label := fun x y k =>
          if k = first then ∑ i, x i else y k - y first
        let encodedState : Label → Label → Matrix OutputBasis OutputBasis ℂ := fun x y =>
          ∑ t : ((k : Fin n) → Fin (krausCount k (x k) (y k))),
            let jointK : Matrix OutputBasis InputBasis ℂ := fun i j =>
              ∏ k, K k (x k) (y k) (t k) (i k) (j k)
            jointK * ρ * jointK.conjTranspose
        let score : ℝ := ((d : ℝ) ^ (2 * n))⁻¹ *
          ∑ x : Label, ∑ y : Label,
            (Matrix.trace (encodedState x y * M (winningOutcome x y))).re
        score = 1 → d ^ n ≤ (∏ k, a k) ∧ d ^ n ≤ (∏ k, q k)
