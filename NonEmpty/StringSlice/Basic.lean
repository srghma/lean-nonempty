module

public import NonEmpty.String
import Init.Data.String.Substring
import Init.Data.String.Lemmas.IsEmpty

@[expose] public section
namespace NonEmpty.StringSlice

/--
A non-empty string slice.

Despite the historical name, this intentionally wraps `String.Slice`, not `Substring.Raw`, because
`String.Slice` is the safe API Lean is moving toward.
-/
structure NonEmptyStringSlice where
  toSlice : String.Slice
  isNonEmpty : toSlice.isEmpty = false := by decide
  deriving Hashable, Ord

-- TODO: if uncomment then HAppend ++ will stop working (macro called binop% which aggressively attempts to unify the operands to a single, homogeneous type before considering heterogeneous HAppend instances)
-- instance : CoeOut NonEmptyStringSlice String.Slice where
--   coe s := s.toSlice

@[inline] instance : ToString NonEmptyStringSlice where
  toString s := s.toSlice.toString

-- instance : Repr NonEmptyStringSlice where
--   reprPrec s p := reprPrec s.toSlice p

@[inline] instance : BEq NonEmptyStringSlice where
  beq a b := a.toSlice == b.toSlice

instance : ReflBEq NonEmptyStringSlice where
  rfl {a} := ReflBEq.rfl (a := a.toSlice)

-- instance : LawfulBEq NonEmptyStringSlice where -- IMPOSSIBLE

@[inline] instance : DecidableEq NonEmptyStringSlice := fun a b =>
  match decEq a.toSlice.str b.toSlice.str with
  | isFalse h => isFalse fun heq => h (congrArg (fun x => x.toSlice.str) heq)
  | isTrue hstr =>
    match decEq a.toSlice.startInclusive.offset b.toSlice.startInclusive.offset with
    | isFalse h => isFalse fun heq => by cases heq; exact h rfl
    | isTrue hstart =>
      match decEq a.toSlice.endExclusive.offset b.toSlice.endExclusive.offset with
      | isFalse h => isFalse fun heq => by cases heq; exact h rfl
      | isTrue hend => isTrue (by
          cases a with | mk sa ha =>
          cases b with | mk sb hb =>
          cases sa with | mk s1 st1 en1 hle1 =>
          cases sb with | mk s2 st2 en2 hle2 =>
          dsimp at hstr hstart hend
          subst hstr
          cases st1; cases st2
          cases en1; cases en2
          dsimp at hstart hend
          subst hstart hend
          rfl)

@[inline] instance : Hashable NonEmptyStringSlice where
  hash s := hash s.toSlice

@[inline] instance : LT NonEmptyStringSlice where
  lt a b := a.toSlice < b.toSlice

@[inline] instance : LE NonEmptyStringSlice where
  le a b := a.toSlice ≤ b.toSlice

@[inline] instance (a b : NonEmptyStringSlice) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.toSlice < b.toSlice))

@[inline] instance (a b : NonEmptyStringSlice) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.toSlice ≤ b.toSlice))

@[inline] instance : Min NonEmptyStringSlice where
  min a b := if a ≤ b then a else b

@[inline] instance : Max NonEmptyStringSlice where
  max a b := if a ≤ b then b else a

@[inline] instance {m : Type u → Type v} [Monad m] : ForIn m NonEmptyStringSlice Char where
  forIn s init f := forIn s.toSlice init f

@[inline] instance : Ord NonEmptyStringSlice where
  compare a b := compare a.toSlice b.toSlice

namespace NonEmptyStringSlice

@[inline] def fromSlice? (s : String.Slice) : Option NonEmptyStringSlice :=
  if h : s.isEmpty = false then some ⟨s, h⟩ else none

@[inline] def fromString? (s : String) : Option NonEmptyStringSlice :=
  fromSlice? s.toSlice

@[inline] def fromSubstringRaw? (s : Substring.Raw) : Option NonEmptyStringSlice :=
  s.toSlice?.bind fromSlice?

@[inline] def toString (s : NonEmptyStringSlice) : String :=
  s.toSlice.copy

@[inline] def toSubstringRaw (s : NonEmptyStringSlice) : Substring.Raw :=
  Substring.Raw.ofSlice s.toSlice

@[inline] def toNonEmptyString (s : NonEmptyStringSlice) : NonEmpty.String.NonEmptyString :=
  NonEmpty.String.NonEmptyString.mk s.toString (by
    simpa only [toString, ne_eq, String.Slice.copy_eq_empty_iff, Bool.not_eq_true] using
      (String.Slice.copy_ne_empty_iff).2 s.isNonEmpty)

@[simp] theorem toString_ne_empty (s : NonEmptyStringSlice) : s.toString ≠ "" := by
  simpa only [toString, ne_eq, String.Slice.copy_eq_empty_iff, Bool.not_eq_true] using
    (String.Slice.copy_ne_empty_iff).2 s.isNonEmpty

@[inline] def front (s : NonEmptyStringSlice) : Char :=
  s.toSlice.front

@[inline] def back (s : NonEmptyStringSlice) : Char :=
  s.toSlice.back

@[inline] instance : HAppend String.Slice NonEmptyStringSlice NonEmptyStringSlice where
  hAppend s1 s2 := ⟨(s1.copy ++ s2.toString).toSlice, by simp only [String.isEmpty_toSlice,
    String.isEmpty_eq_false_iff, ne_eq, String.append_eq_empty_iff, String.Slice.copy_eq_empty_iff,
    toString_ne_empty, and_false, not_false_eq_true]⟩

@[inline] instance : HAppend NonEmptyStringSlice String.Slice NonEmptyStringSlice where
  hAppend s1 s2 := ⟨(s1.toString ++ s2.copy).toSlice, by simp only [String.isEmpty_toSlice,
    String.isEmpty_eq_false_iff, ne_eq, String.append_eq_empty_iff, toString_ne_empty,
    String.Slice.copy_eq_empty_iff, false_and, not_false_eq_true]⟩

@[inline] instance : Append NonEmptyStringSlice where
  append s1 s2 := ⟨(s1.toString ++ s2.toString).toSlice, by simp only [String.isEmpty_toSlice,
    String.isEmpty_eq_false_iff, ne_eq, String.append_eq_empty_iff, toString_ne_empty, and_self,
    not_false_eq_true]⟩

-- ============================================================
-- Coercions (downgraders)
-- ============================================================

-- /-- Coerce a `NonEmptyStringSlice` to a `NonEmptyString` (via `.toNonEmptyString`).
--     Transitively, `NonEmptyStringSlice → NonEmptyString → String` is also available. -/
-- TODO: if uncomment then HAppend ++ will stop working (macro called binop% which aggressively attempts to unify the operands to a single, homogeneous type before considering heterogeneous HAppend instances)
-- @[inline]
-- instance : CoeOut NonEmptyStringSlice NonEmpty.String.NonEmptyString where
--   coe s := s.toNonEmptyString

end NonEmptyStringSlice

end NonEmpty.StringSlice
