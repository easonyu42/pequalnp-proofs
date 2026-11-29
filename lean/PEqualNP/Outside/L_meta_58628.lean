import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58628 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409270 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
