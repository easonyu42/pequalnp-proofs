import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55534 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311996 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [12, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
