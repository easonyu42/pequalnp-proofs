import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

/-! The point ![true, true, false, false, false, false, false] (index 3) is not in the relation but is the affine combination over ZMod 2 of its points
1*[0], 1*[1], 1*[2] (coefficients sum to 1): the hull has a 0/1 point more than the relation. -/

theorem PEqualNP.Outside.L_lib_4082 :
  (¬ (let rel : Finset (Fin 7 → Bool) :=
          Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 40, 44, 45, 56, 60, 61, 66, 67, 71, 82, 83, 87, 99, 102, 103, 105, 107, 109, 110, 111, 115, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
        let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
        let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
          ∃ c : (Fin 7 → Bool) → ZMod k,
            (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
        let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
          @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
            Finset.univ
        hull 2 rel = rel)) := by
  intro h
  have hx := Finset.ext_iff.mp h ![true, true, false, false, false, false, false]
  refine absurd (hx.mp ?_) (by decide +kernel)
  refine (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then (1 : ZMod 2) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then (1 : ZMod 2) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then (1 : ZMod 2) else 0, ?_⟩
  decide +kernel
