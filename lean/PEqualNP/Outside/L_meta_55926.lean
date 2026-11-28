import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584623 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [15, 12]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
