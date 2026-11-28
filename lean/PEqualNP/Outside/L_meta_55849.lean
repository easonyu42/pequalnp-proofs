import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55849 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270550948 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
