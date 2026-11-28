import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55923 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584245 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [13, 5]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
