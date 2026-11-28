import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55801 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549417 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 5]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 13]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
