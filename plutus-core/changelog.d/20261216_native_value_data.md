### Added

- Builtin semantics H adds a native Value constructor to Data. Under H,
  `chooseData` takes a sixth branch, and `valueData` and `unValueData` wrap
  and unwrap native values in constant time.
