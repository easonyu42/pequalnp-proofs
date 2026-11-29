import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58128 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375865 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [9, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [17, 16]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
