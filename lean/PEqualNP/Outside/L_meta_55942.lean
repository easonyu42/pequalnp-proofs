import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649647 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [15, 12]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
