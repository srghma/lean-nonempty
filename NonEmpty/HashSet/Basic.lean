module

public import NonEmpty.ListCorrectByConstruction.Basic
public import Std.Data.HashSet.Basic
public import Std.Data.HashSet.Lemmas

@[expose] public section

namespace NonEmpty.HashSet

open NonEmpty.ListCorrectByConstruction

structure NonEmptyHashSet (α : Type u) [BEq α] [Hashable α] where
  toHashSet : Std.HashSet α
  isNonEmpty : toHashSet.isEmpty = false

namespace NonEmptyHashSet

-- NOTE: wont work for String.Slice bc it cannot have LawfulHashable
@[inline] def singleton {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (a : α) : NonEmptyHashSet α :=
  ⟨(∅ : Std.HashSet α).insert a, Std.HashSet.isEmpty_insert⟩

abbrev insert {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : NonEmptyHashSet α) (a : α) : NonEmptyHashSet α :=
  ⟨s.toHashSet.insert a, Std.HashSet.isEmpty_insert⟩

@[inline] instance {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] :
    Singleton α (NonEmptyHashSet α) := ⟨singleton⟩

@[inline] instance {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] :
    Insert α (NonEmptyHashSet α) := ⟨fun a s => s.insert a⟩

@[inline] instance {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Inhabited α] :
    Inhabited (NonEmptyHashSet α) := ⟨singleton default⟩

@[inline] def containsThenInsert {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : NonEmptyHashSet α) (a : α) : Bool × NonEmptyHashSet α :=
  let res := s.toHashSet.containsThenInsert a
  ⟨res.1, ⟨res.2, by rw [Std.HashSet.containsThenInsert_snd]; exact Std.HashSet.isEmpty_insert⟩⟩

/-- Uses `Std.HashSet.ofList` (`HashMap.unitOfList`). Note that if `xs` contains duplicates wrt `==`,
`ofList` keeps the last occurrence whereas `foldl insert` keeps the first. -/
@[inline] def ofNonEmptyList {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : NonEmptyList α) : NonEmptyHashSet α :=
  ⟨(Std.HashSet.ofList xs.tail).insert xs.head, Std.HashSet.isEmpty_insert⟩

@[inline] def ofList? {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : List α) : Option (NonEmptyHashSet α) :=
  match xs with
  | [] => none
  | x :: tail => some ⟨(Std.HashSet.ofList tail).insert x, Std.HashSet.isEmpty_insert⟩

@[inline] def ofArray? {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : Array α) : Option (NonEmptyHashSet α) :=
  if h : 0 < xs.size then
    let init : NonEmptyHashSet α :=
      ⟨(Std.HashSet.emptyWithCapacity xs.size).insert xs[0], Std.HashSet.isEmpty_insert⟩
    some (xs.foldl (fun acc x => acc.insert x) init (start := 1))
  else
    none

abbrev contains {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (a : α) : Bool :=
  s.toHashSet.contains a

@[inline] instance {α : Type u} [BEq α] [Hashable α] : Membership α (NonEmptyHashSet α) where
  mem s a := a ∈ s.toHashSet

@[inline] instance {α : Type u} [BEq α] [Hashable α] {s : NonEmptyHashSet α} {a : α} :
    Decidable (a ∈ s) :=
  inferInstanceAs (Decidable (a ∈ s.toHashSet))

@[inline] def erase? {α : Type u} [BEq α] [Hashable α]
    (s : NonEmptyHashSet α) (a : α) : Option (NonEmptyHashSet α) :=
  let r := s.toHashSet.erase a
  if h : r.isEmpty = false then some ⟨r, h⟩ else none

abbrev size {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) : Nat :=
  s.toHashSet.size

@[inline] def get? {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (a : α) : Option α :=
  s.toHashSet.get? a

@[inline] def get {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (a : α) (h : a ∈ s) : α :=
  s.toHashSet.get a h

@[inline] def getD {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (a : α) (fallback : α) : α :=
  s.toHashSet.getD a fallback

@[inline] def get! {α : Type u} [BEq α] [Hashable α] [Inhabited α] (s : NonEmptyHashSet α) (a : α) : α :=
  s.toHashSet.get! a

abbrev toList {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) : List α :=
  s.toHashSet.toList

abbrev toArray {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) : Array α :=
  s.toHashSet.toArray

@[inline] def foldM {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m] {β : Type v}
    (f : β → α → m β) (init : β) (s : NonEmptyHashSet α) : m β :=
  s.toHashSet.foldM f init

@[inline] def fold {α : Type u} [BEq α] [Hashable α] {β : Type v}
    (f : β → α → β) (init : β) (s : NonEmptyHashSet α) : β :=
  s.toHashSet.fold f init

@[inline] def forM {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m]
    (f : α → m PUnit) (s : NonEmptyHashSet α) : m PUnit :=
  s.toHashSet.forM f

@[inline] def forIn {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m] {β : Type v}
    (f : α → β → m (ForInStep β)) (init : β) (s : NonEmptyHashSet α) : m β :=
  s.toHashSet.forIn f init

instance {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m] :
    ForM m (NonEmptyHashSet α) α where
  forM s f := s.forM f

instance {α : Type u} [BEq α] [Hashable α] {m : Type v → Type w} [Monad m] :
    ForIn m (NonEmptyHashSet α) α where
  forIn s init f := s.forIn f init

@[inline] def filter? {α : Type u} [BEq α] [Hashable α]
    (f : α → Bool) (s : NonEmptyHashSet α) : Option (NonEmptyHashSet α) :=
  let r := s.toHashSet.filter f
  if h : r.isEmpty = false then some ⟨r, h⟩ else none

abbrev all {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (p : α → Bool) : Bool :=
  s.toHashSet.all p

abbrev any {α : Type u} [BEq α] [Hashable α] (s : NonEmptyHashSet α) (p : α → Bool) : Bool :=
  s.toHashSet.any p

@[inline] def union {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (a b : NonEmptyHashSet α) : NonEmptyHashSet α :=
  ⟨a.toHashSet ∪ b.toHashSet, by simp [Std.HashSet.isEmpty_union, a.isNonEmpty]⟩

instance {α : Type u} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] :
    Union (NonEmptyHashSet α) := ⟨union⟩

@[inline] def inter? {α : Type u} [BEq α] [Hashable α]
    (a b : NonEmptyHashSet α) : Option (NonEmptyHashSet α) :=
  let r := a.toHashSet ∩ b.toHashSet
  if h : r.isEmpty = false then some ⟨r, h⟩ else none

@[inline] def diff? {α : Type u} [BEq α] [Hashable α]
    (a b : NonEmptyHashSet α) : Option (NonEmptyHashSet α) :=
  let r := a.toHashSet \ b.toHashSet
  if h : r.isEmpty = false then some ⟨r, h⟩ else none

/-- Delegates to `Std.HashSet.beq`, which checks sizes and short-circuits on the first mismatch. -/
@[inline] instance {α : Type u} [BEq α] [Hashable α] : BEq (NonEmptyHashSet α) where
  beq a b := a.toHashSet == b.toHashSet

/-- Order-independent hash using XOR over element hashes. -/
@[inline] instance {α : Type u} [BEq α] [Hashable α] : Hashable (NonEmptyHashSet α) where
  hash s := s.toHashSet.fold (init := 0) (fun acc x => acc ^^^ hash x)

instance {α : Type u} [BEq α] [Hashable α] [Repr α] : Repr (NonEmptyHashSet α) where
  reprPrec s prec := reprPrec s.toHashSet prec

end NonEmptyHashSet

end NonEmpty.HashSet
