import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55677 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409142 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
