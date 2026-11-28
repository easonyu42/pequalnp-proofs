import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180797 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
