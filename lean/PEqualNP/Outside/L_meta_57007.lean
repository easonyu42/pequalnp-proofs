import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57007 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180924 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 14]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
