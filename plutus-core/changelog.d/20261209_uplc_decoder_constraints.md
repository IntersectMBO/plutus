### Changed

UPLC's `decodeTerm` is now a method of `DecodeTerm`.

```diff
 decodeTerm
   :: forall name uni fun ann
-   . (Closed uni, Flat fun, Flat ann, Flat name, Flat (Binder name))
+   . DecodeTerm name uni fun ann
   => (forall a. uni (Esc a) -> Get a)
   -> Version
   -> (SomeTypeIn uni -> Maybe String)
   -> (fun -> Maybe String)
   -> (Int -> Maybe String)
   -> Get (Term name uni fun ann)
```

`decodeProgram` now uses the same `DecodeTerm name uni fun ann` constraint.
