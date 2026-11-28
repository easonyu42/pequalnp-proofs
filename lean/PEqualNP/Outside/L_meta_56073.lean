import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56073 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270765755 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [11, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
