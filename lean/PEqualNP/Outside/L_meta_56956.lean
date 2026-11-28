import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56956 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180787 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [14, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
