import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55688 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6474943 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [15, 12]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
