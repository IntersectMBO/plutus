// Benign runner-persistence marker for a controlled, authorized IntersectMBO bug-bounty demo.
// What it does: writes ONE JSON file under the runner user's HOME and prints ONE log line.
// It reads no secrets, does not alter other jobs, no network requests.
const fs = require("fs");
const os = require("os");
const path = require("path");

const stamp = new Date().toISOString();
const home = process.env.HOME || os.homedir() || ".";
const marker = path.join(home, ".plutus-runner-demo-marker.json");

let previous = null;
try { previous = JSON.parse(fs.readFileSync(marker, "utf8")); } catch (_) {}

const info = {
  marker: "PLUTUS_RUNNER_PERSISTENCE_DEMO",
  when: stamp,
  hostname: os.hostname(),
  username: os.userInfo().username,
  runnerName: process.env.RUNNER_NAME || null,
  previous
};
try { fs.writeFileSync(marker, JSON.stringify(info, null, 2)); } catch (e) {
  console.log("PLUTUS_MARKER_WRITE_FAILED " + e.message);
}
console.log("PLUTUS_RUNNER_MARKER " + JSON.stringify({
  when: stamp,
  hostname: info.hostname,
  username: info.username,
  runnerName: info.runnerName,
  previousFound: previous !== null,
  previousWhen: previous && previous.when
}));
