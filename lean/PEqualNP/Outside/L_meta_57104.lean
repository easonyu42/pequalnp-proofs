import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181934 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 14]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
