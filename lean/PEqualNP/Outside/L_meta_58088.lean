import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58088 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312761 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [16, 7]⟩, ⟨.or, [17, 15]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
