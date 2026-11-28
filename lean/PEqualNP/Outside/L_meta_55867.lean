import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55867 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583212 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 9]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
