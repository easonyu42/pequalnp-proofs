import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55935 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270648998 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 12]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
