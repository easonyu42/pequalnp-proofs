import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56949 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180539 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 13]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
