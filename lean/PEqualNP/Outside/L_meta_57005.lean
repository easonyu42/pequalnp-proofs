import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57005 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 12]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
