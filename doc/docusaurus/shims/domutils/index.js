// domutils < 4.1.0 has open security advisories with no 2.x/3.x backport, but
// domutils 4 removed helpers that cheerio-select and css-select 4/5 still call.
// This re-exports the real domutils 4 and adds those helpers back.
//
// Remove this shim, and the "domutils" resolution in ../../package.json, once
// cheerio and css-select in yarn.lock depend on domutils 4 themselves.
const domutils = require("domutils-v4");
const {
  isTag,
  isCDATA,
  isText,
  isComment,
  isDocument,
  hasChildren,
} = require("domhandler");

module.exports = {
  ...domutils,
  isTag,
  isCDATA,
  isText,
  isComment,
  isDocument,
  hasChildren,
  findOneChild: (test, nodes) => nodes.find(test),
};
