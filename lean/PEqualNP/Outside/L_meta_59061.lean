import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_59061 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860847 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [17, 12]⟩, ⟨.or, [18, 15]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
