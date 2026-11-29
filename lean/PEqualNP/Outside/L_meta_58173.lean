import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58173 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491323 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
