import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56891 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165048 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
