import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57103 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181817 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
