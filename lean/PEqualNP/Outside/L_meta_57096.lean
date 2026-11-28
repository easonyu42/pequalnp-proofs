import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57096 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181307 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
