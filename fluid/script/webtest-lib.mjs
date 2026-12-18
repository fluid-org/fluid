import puppeteer from "puppeteer"

const TIMEOUT = 60000
const LOGGING = true
const HEADLESS = process.env.HEADLESS !== "false"
const DESKTOP = { width: 1200, height: 800, deviceScaleFactor: 1.0 }
const MOBILE = { width: 390, height: 844, deviceScaleFactor: 2.0, isMobile: true }
const VIEWPORT = process.env.MOBILE ? MOBILE : DESKTOP

function log(msg) {
   if (LOGGING) console.log(msg)
}

function testOutcome(pass, msg) {
   const sym = pass ? "\x1b[32m ✔\x1b[0m" : "\x1b[31m ✖\x1b[0m"
   console.log(`${sym} ${msg}`)
   if (!pass) throw new Error("Test failed")
}

async function launchBrowser(browserName) {
   return puppeteer.launch({
      browser: browserName,
      headless: HEADLESS,
      defaultViewport: VIEWPORT,
      protocolTimeout: 300000,
   })
}

const BROWSERS = (process.env.BROWSERS || "firefox,chrome").split(",")

// Relaunching Firefox fails intermittently, so browsers are reused across pages.
const browsers = {}

async function getBrowser(browserName) {
   if (!browsers[browserName]) {
      browsers[browserName] = await launchBrowser(browserName)
   }
   return browsers[browserName]
}

export async function closeBrowsers() {
   for (const name of Object.keys(browsers)) {
      await browsers[name].close()
      delete browsers[name]
   }
}

export async function waitFor(page, selector, { visible = true, timeout = TIMEOUT } = {}) {
   log(`Waiting for ${selector}${visible ? "" : " (any)"}`)
   try {
      await page.waitForSelector(selector, { timeout, visible })
      log("-> found")
      testOutcome(true, `${selector}: exists`)
   } catch (e) {
      testOutcome(false, `${selector}: ${e.message}`)
   }
}

export async function waitForHidden(page, selector) {
   log(`Waiting for ${selector} (hidden)`)
   await page.waitForSelector(selector, { timeout: TIMEOUT, visible: false })
   log("-> found")
}

export async function click(page, selector) {
   await page.click(selector)
   testOutcome(true, `${selector}: click`)
}

export async function dispatchMouseDown(page, selector, button = 0) {
   await page.evaluate((sel, btn) => {
      document.querySelector(sel).dispatchEvent(new MouseEvent('mousedown', { bubbles: true, button: btn }))
   }, selector, button)
   testOutcome(true, `${selector}: mousedown (button=${button})`)
}

export async function checkAttribute(page, selector, attr, expected) {
   const found = await page.$eval(selector, (el, a) => el.getAttribute(a), attr)
   const pass = found === expected
   const errorMsg = pass ? "" : ` (got "${found}")`
   testOutcome(pass, `${selector}: ${attr} == "${expected}"${errorMsg}`)
}

export async function checkAttributeContains(page, selector, attr, expected) {
   const found = await page.$eval(selector, (el, a) => el.getAttribute(a), attr)
   const pass = found.includes(expected)
   const errorMsg = pass ? "" : ` (got "${found}")`
   testOutcome(pass, `${selector}: ${attr} contains "${expected}"${errorMsg}`)
}

export async function checkTextContent(page, selector, expected) {
   await waitFor(page, selector)
   const text = await page.$eval(selector, el => el.textContent)
   const pass = text === expected
   testOutcome(pass, `${selector}: text == "${expected}"${pass ? "" : ` (got "${text}")`}`)
}

export async function checkComputedStyle(page, selector, property, expected) {
   await waitFor(page, selector)
   const value = await page.$eval(selector, (el, prop) => getComputedStyle(el)[prop], property)
   const pass = value === expected
   testOutcome(pass, `${selector}: ${property} == "${expected}"${pass ? "" : ` (got "${value}")`}`)
}

export async function checkCount(page, selector, expected) {
   const count = await page.$$eval(selector, els => els.length)
   const pass = count === expected
   testOutcome(pass, `${selector}: count == ${expected}${pass ? "" : ` (got ${count})`}`)
}

export async function checkCountAtLeast(page, selector, minimum) {
   const count = await page.$$eval(selector, els => els.length)
   const pass = count >= minimum
   testOutcome(pass, `${selector}: count >= ${minimum}${pass ? ` (got ${count})` : ` (got ${count})`}`)
}

// Whether element is topmost at its centre, and so neither covered nor clipped
export async function checkTopmost(page, selector, expected) {
   await waitFor(page, selector, { visible: false })
   const topmost = await page.$eval(selector, el => {
      el.scrollIntoView({ block: "center" })
      const r = el.getBoundingClientRect()
      return document.elementFromPoint(r.left + r.width / 2, r.top + r.height / 2) === el
   })
   const pass = topmost === expected
   testOutcome(pass, `${selector}: topmost == ${expected}${pass ? "" : ` (got ${topmost})`}`)
}

export async function getBoundingBox(page, selector) {
   return page.$eval(selector, el => {
      const r = el.getBoundingClientRect()
      return { left: r.left, right: r.right, top: r.top, bottom: r.bottom, width: r.width, height: r.height }
   })
}

export async function checkAlignment(page, sel1, sel2, edge) {
   const box1 = await getBoundingBox(page, sel1)
   const box2 = await getBoundingBox(page, sel2)
   const val1 = Math.round(box1[edge])
   const val2 = Math.round(box2[edge])
   const pass = Math.abs(val1 - val2) <= 1
   testOutcome(pass, `${sel1} and ${sel2}: ${edge} aligned${pass ? "" : ` (${val1} vs ${val2})`}`)
}

export async function checkWidthApprox(page, selector, expected, tolerance = 5) {
   const box = await getBoundingBox(page, selector)
   const pass = Math.abs(box.width - expected) <= tolerance
   testOutcome(pass, `${selector}: width ≈ ${expected}${pass ? "" : ` (got ${Math.round(box.width)})`}`)
}

// Matches once every figure has replaced its loading placeholder
const READY = "body:not(:has(.fig-loading))"

export async function waitForReady(page, timeout = TIMEOUT) {
   await waitFor(page, READY, { timeout })
}

export async function clickToggle(page) {
   await waitForReady(page)
   // data pane hidden by class (Svelte page) or by unchecked toggle; drop class selector with Svelte components
   const toggle = "[title='Show data pane']"
   const unchecked = `:has(input${toggle}:not(:checked))`
   await waitFor(page, `#grid:is(.data-pane-hidden, ${unchecked})`)
   await waitFor(page, toggle)
   await click(page, toggle)
   await waitFor(page, `#grid:not(.data-pane-hidden, ${unchecked})`)
}

async function browserTests(url, browserName, viewport, tests, loadTimeout = TIMEOUT) {
   const label = viewport === MOBILE ? "mobile" : "desktop"
   log(`browserTests: ${browserName} (${label})`)
   const browser = await getBrowser(browserName)
   const page = await browser.newPage()
   const browserErrors = []
   const noteError = e => { log(`[browser error] ${e}`); browserErrors.push(e) }
   // Fluid surfaces uncaught errors via console.log ("Error: ..."), so match on
   // text, not level (this also skips the benign 404 resource-load console.errors).
   page.on("console", msg => { const t = msg.text(); if (t.startsWith("Error:")) noteError(t) })
   page.on("pageerror", err => { if (!/Permission denied to access property/.test(err.message)) noteError(err.message) })
   await page.setViewport(viewport)
   for (const test of tests) {
      await page.goto(url)
      await waitForReady(page, loadTimeout)
      await test(page)
      await waitForReady(page, loadTimeout)
   }
   await page.close()
   if (browserErrors.length) testOutcome(false, `browser error(s): ${browserErrors.join("; ")}`)
}

const BASE_URL = process.env.BASE_URL || "http://127.0.0.1:8080"

export async function testURL(suffix, tests, { loadTimeout = TIMEOUT } = {}) {
   const url = `${BASE_URL}/${suffix}`
   for (const browser of BROWSERS) await browserTests(url, browser, VIEWPORT, tests, loadTimeout)
}

export async function testMobile(suffix, tests) {
   const url = `${BASE_URL}/${suffix}`
   for (const browser of BROWSERS) await browserTests(url, browser, MOBILE, tests)
}
