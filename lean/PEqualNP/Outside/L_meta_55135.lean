import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55135 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197431 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [10]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [9, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
