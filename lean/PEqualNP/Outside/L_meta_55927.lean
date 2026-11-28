import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55927 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584752 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
