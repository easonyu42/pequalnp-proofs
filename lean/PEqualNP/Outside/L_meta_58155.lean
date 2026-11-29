import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58155 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409657 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [16, 17]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
