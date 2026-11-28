import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55799 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549408 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 8]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
