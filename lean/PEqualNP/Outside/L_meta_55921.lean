import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55921 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584241 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
