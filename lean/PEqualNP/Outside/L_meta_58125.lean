import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58125 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375607 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [12]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
