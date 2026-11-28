import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55744 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6524605 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [11, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
