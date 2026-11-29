import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198196 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [18, 12]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
