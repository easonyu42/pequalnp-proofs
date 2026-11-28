import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55159 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198067 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
