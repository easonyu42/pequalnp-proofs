import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57004 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180904 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
