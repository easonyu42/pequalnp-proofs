import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55196 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198587 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
