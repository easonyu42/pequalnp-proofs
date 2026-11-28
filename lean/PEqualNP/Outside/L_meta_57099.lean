import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57099 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181561 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [14, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
