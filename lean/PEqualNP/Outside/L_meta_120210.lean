import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120210 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421863 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.and, [8, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [5, 17]⟩], 18⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide
  · decide +kernel
