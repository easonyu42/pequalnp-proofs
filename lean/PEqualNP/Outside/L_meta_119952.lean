import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_119952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18127971 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
