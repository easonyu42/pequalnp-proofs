import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76450 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67965692725 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [2, 8]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [12, 18]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [13, 19]⟩, ⟨.or, [17, 16]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [22, 21]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [26, 5]⟩], 27⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
