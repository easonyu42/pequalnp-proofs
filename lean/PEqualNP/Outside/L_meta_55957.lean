import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55957 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666687 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [7, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
