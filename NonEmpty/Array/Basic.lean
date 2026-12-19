module

import NonEmpty.String.Basic
public import NonEmpty.DowngradeMap

public section
namespace NonEmpty.Array

structure NonEmptyArray (α : Type u) where
  toArray : Array α
  isNonEmpty : toArray.size > 0 := by decide
  deriving Hashable, Ord, Repr, DecidableEq --, BEq, ReflBEq, LawfulBEq (maybe in future will be supported)

instance [ToString α] : ToString (NonEmptyArray α) where
  toString a := "#!" ++ toString a.toArray

instance [Inhabited α] : Inhabited (NonEmptyArray α) where
  default := ⟨#[default], by exact Nat.zero_lt_succ _⟩

instance [BEq α] : BEq (NonEmptyArray α) where
  beq a b := a.toArray == b.toArray

instance [BEq α] [ReflBEq α] : ReflBEq (NonEmptyArray α) where
  rfl {a} := ReflBEq.rfl (a := a.toArray)

instance [BEq α] [LawfulBEq α] : LawfulBEq (NonEmptyArray α) where
  eq_of_beq {a b} h := by
    have h' : a.toArray = b.toArray := eq_of_beq h
    cases a
    cases b
    congr
  rfl {a} := ReflBEq.rfl (a := a.toArray)

instance [LT (Array α)] : LT (NonEmptyArray α) where
  lt a b := a.toArray < b.toArray

instance [LE (Array α)] : LE (NonEmptyArray α) where
  le a b := a.toArray ≤ b.toArray

instance [LT (Array α)] (a b : NonEmptyArray α) [Decidable (a.toArray < b.toArray)] : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.toArray < b.toArray))

instance [LE (Array α)] (a b : NonEmptyArray α) [Decidable (a.toArray ≤ b.toArray)] : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.toArray ≤ b.toArray))

instance [LE (Array α)] [DecidableRel (@LE.le (Array α) _)] : Min (NonEmptyArray α) where
  min a b := if a ≤ b then a else b

instance [LE (Array α)] [DecidableRel (@LE.le (Array α) _)] : Max (NonEmptyArray α) where
  max a b := if a ≤ b then b else a

instance {m : Type u → Type v} [Monad m] : ForIn m (NonEmptyArray α) α where
  forIn s init f := forIn s.toArray init f

instance : GetElem (NonEmptyArray α) Nat α (fun xs i => i < xs.toArray.size) where
  getElem xs i h := xs.toArray[i]'h

instance : Append (NonEmptyArray α) where
  append a b := ⟨a.toArray ++ b.toArray, by
    simp_all only [Array.size_append, gt_iff_lt]
    exact Nat.add_pos_left a.isNonEmpty b.toArray.size
  ⟩

instance : HAppend (Array α) (NonEmptyArray α) (NonEmptyArray α) where
  hAppend a b := ⟨a ++ b.toArray, by
    simp_all only [Array.size_append, gt_iff_lt]
    exact Nat.add_pos_right a.size b.isNonEmpty
  ⟩

instance : HAppend (NonEmptyArray α) (Array α) (NonEmptyArray α) where
  hAppend a b := ⟨a.toArray ++ b, by
    simp_all only [Array.size_append, gt_iff_lt]
    exact Nat.add_pos_left a.isNonEmpty b.size
  ⟩

namespace NonEmptyArray

abbrev fromArray? (xs : Array α) : Option (NonEmptyArray α) :=
  if h : xs.size > 0 then some ⟨xs, h⟩ else none

abbrev fromArray! [Inhabited α] (xs : Array α) : NonEmptyArray α :=
  match NonEmptyArray.fromArray? xs with
  | some xs => xs
  | none => panic! "Expected non-empty list"

abbrev head (xs : NonEmptyArray α) : α :=
  xs.toArray[0]'xs.isNonEmpty

abbrev tail (xs : NonEmptyArray α) : Array α :=
  xs.toArray[1:]

abbrev cons (a : α) (xs : NonEmptyArray α) : NonEmptyArray α :=
  ⟨#[a] ++ xs.toArray, by grind only [List.length_cons, = Vector.toArray_empty, → Array.eq_empty_of_append_eq_empty, Array.size_append, List.size_toArray]⟩

abbrev cons' (a : α) (xs : Array α) : NonEmptyArray α :=
  ⟨#[a] ++ xs, by grind only [List.length_cons, = Vector.toArray_empty, → Array.eq_empty_of_append_eq_empty, Array.size_append,
  List.size_toArray]⟩

abbrev singleton (a : α) : NonEmptyArray α := ⟨#[a], by grind only [List.length_cons, List.size_toArray]⟩

abbrev size (xs : NonEmptyArray α) : Nat := xs.toArray.size

abbrev get (xs : NonEmptyArray α) (i : Fin xs.toArray.size) : α :=
  xs.toArray[i]'i.isLt

abbrev get? (xs : NonEmptyArray α) (i : Nat) : Option α :=
  xs.toArray[i]?

abbrev map (f : α → β) (xs : NonEmptyArray α) : NonEmptyArray β := ⟨xs.toArray.map f, by
  simp_all only [Array.size_map]
  exact xs.isNonEmpty
⟩

abbrev append (nel1 : NonEmptyArray α) (nel2 : NonEmptyArray α) : NonEmptyArray α := ⟨nel1.toArray ++ nel2.toArray, by
  simp only [Array.size_append]
  exact Nat.add_pos_left nel1.isNonEmpty nel2.toArray.size
⟩

abbrev mapM [Monad m] [Inhabited β] (f : α → m β) (as : NonEmptyArray α) : m (NonEmptyArray β) :=
  return (NonEmptyArray.fromArray! (← as.toArray.mapM f))

end NonEmptyArray

section


-- Macro for creating non-empty list literals
syntax "#![" withoutPosition(term,*,?) "]" : term

macro_rules
  | `(#![ $elems,* ]) => do
    let terms := elems.getElems
    if terms.isEmpty then
      Lean.Macro.throwError "#! literal must contain at least one element"
    else
      ``(NonEmptyArray.mk #[$elems,*] (by decide))

example : NonEmptyArray Nat := #![1, 2, 3]
example : NonEmptyArray String := #!["hello", "world"]
example : NonEmptyArray Nat := #![10]

#guard (#![1, 2, 3]).head = 1
#guard (#![1, 2, 3]).tail = #[2, 3]
#guard (#![1, 2, 3]).size = 3

-- ============================================================
-- Coercions (downgraders)
-- ============================================================

/-- Automatically coerce `NonEmptyArray` to its underlying `Array`. -/
@[inline]
instance : CoeOut (NonEmptyArray α) (Array α) where
  coe xs := xs.toArray

@[inline]
instance : NonEmpty.DowngradeMap NonEmptyArray where
  map := NonEmptyArray.map

end
