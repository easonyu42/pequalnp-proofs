import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6475198 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
