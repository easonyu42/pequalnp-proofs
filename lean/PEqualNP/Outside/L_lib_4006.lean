import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

/-! The point ![true, true, false, false, false, false, false] (index 3) is not in the relation but is the affine combination over ZMod 3 of its points
2*[0], 1*[1], 1*[2] (coefficients sum to 1): the hull has a 0/1 point more than the relation. -/

theorem PEqualNP.Outside.L_lib_4006 :
  (¬ (let rel : Finset (Fin 7 → Bool) :=
          Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 16, 18, 20, 22, 24, 26, 36, 40, 41, 52, 56, 71, 75, 86, 87, 91, 101, 103, 105, 107, 109, 111, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
        let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
        let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
          ∃ c : (Fin 7 → Bool) → ZMod k,
            (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
        let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
          @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
            Finset.univ
        hull 3 rel = rel)) := by
  intro h
  have hx := Finset.ext_iff.mp h ![true, true, false, false, false, false, false]
  refine absurd (hx.mp ?_) (by decide +kernel)
  refine (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then (2 : ZMod 3) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then (1 : ZMod 3) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then (1 : ZMod 3) else 0, ?_⟩
  decide +kernel
