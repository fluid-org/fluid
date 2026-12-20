import {
   checkAlignment, checkAttribute, checkAttributeContains, checkComputedStyle, checkCount, checkCountAtLeast,
   checkTextContent, checkTopmost, checkWidthApprox, click, clickToggle, dispatchMouseDown, testURL, waitFor
} from "@fluid-org/fluid/script/webtest-lib.mjs"

export const main = async () => {
   await testURL("co2", [
      async page => {
         const yTick = n => `#fig-output > svg:nth-of-type(${n}) g.y-axis .tick text`
         await checkTextContent(page, yTick(1), "350.0")
         await checkTextContent(page, yTick(2), "0.0")
         await checkTextContent(page, yTick(3), "320.0")
         // Points outside Fixed domain clipped
         const point = n => `#fig-output > svg:nth-of-type(3) circle.linechart-point:nth-of-type(${n})`
         await checkTopmost(page, point(1), false)
         await checkTopmost(page, point(4), true)
         await checkTopmost(page, point(8), false)
         // Padded(0.05) extends data range 315 to 432 to 309.15 to 437.85, so ticks every 5 start at 310 and end at 435
         const paddedTick = which => `#fig-output > svg:nth-of-type(4) g.y-axis > g.tick:${which}-of-type text`
         await checkTextContent(page, paddedTick("first"), "310.0")
         await checkTextContent(page, paddedTick("last"), "435.0")
      }
   ])

   await testURL("ticks", [
      async page => {
         const axis = (n, a) => `#fig-output > svg:nth-of-type(${n}) g.${a}-axis > g.tick`
         await waitFor(page, axis(3, "y"))
         const checkTicks = async (n, a, labels) => {
            await checkCount(page, axis(n, a), labels.length)
            for (const [k, label] of labels.entries())
               await checkTextContent(page, `${axis(n, a)}:nth-of-type(${k + 1}) text`, label)
         }
         const years = ["1960", "1970", "1980", "1990", "2000", "2010", "2020"]
         await checkTicks(1, "x", years)
         await checkTicks(1, "y", ["300", "325", "350", "375", "400", "425", "450"])
         await checkTicks(2, "x", ["2024.00", "2024.25", "2024.50", "2024.75"])
         await checkTicks(2, "y", ["0.75", "1.00", "1.25"])
         await checkTicks(3, "x", years)
         await checkTicks(3, "y", ["320", "340", "360", "380", "400", "420"])
      }
   ])

   await testURL("link", [
      async page => {
         const link = n => `#fig-output .para-text text.link:nth-of-type(${n})`
         const checkLink = async (n, label, title) => {
            await checkTextContent(page, link(n), label)
            await checkAttribute(page, link(n), "title", title)
         }
         await checkLink(1, "floats", "[1.5, 2.25, 3.0]")
         await checkLink(2, "pairs", `[("a", 1), ("b", 2)]`)
         // 60 ids print to more than 200 characters, so are cut there
         const ids = `[${Array.from({ length: 60 }, (_, n) => n + 1).join(", ")}]`
         await checkLink(3, "a long list", `${ids.slice(0, 200)}…`)
      },
      async page => {
         // Figure in text column of 800 pixels, with paragraph aligned to heading
         await waitFor(page, "#fig-output .para-text")
         await checkWidthApprox(page, "#grid > div.flex-left-align:last-child", 800)
         await checkAlignment(page, "#grid h3", "#fig-output .para-text", "left")
      },
      async page => {
         const link = n => `#fig-output .para-text text.link:nth-of-type(${n})`
         const selected = "#fig-input-rows .table-cell.selected-primary-transient"
         await clickToggle(page)
         await waitFor(page, "#fig-input-rows .table-cell")
         await checkCount(page, "#fig-input-rows .table-cell[class*='selected']", 0)
         await checkComputedStyle(page, link(1), "color", "rgb(0, 0, 0)")
         await checkComputedStyle(page, link(2), "borderBottomStyle", "none")
         // Fields id and value of first three rows; other links on the same fields underlined
         await page.hover(link(1))
         await checkComputedStyle(page, link(1), "color", "rgb(0, 0, 255)")
         await checkComputedStyle(page, link(2), "borderBottomStyle", "solid")
         await checkComputedStyle(page, link(3), "borderBottomStyle", "solid")
         await checkCount(page, selected, 6)
         // Fields name and id of first two rows
         await page.hover(link(2))
         await checkComputedStyle(page, link(2), "color", "rgb(0, 0, 255)")
         await checkComputedStyle(page, link(1), "color", "rgb(0, 0, 0)")
         await checkCount(page, selected, 4)
      }
   ])

   // Convolution: 5×5 output matrix
   const rows = 5, cols = 5
   await testURL("convolution", [
      async page => {
         await waitFor(page, "svg#fig-output")
         await checkCount(page, "#fig-output .matrix-cell", rows * cols)
         await checkCount(page, "#fig-output .matrix-cell-text", rows * cols)
         await checkCount(page, "#fig-output .matrix-cell-hBorder", (rows + 1) * cols)
         await checkCount(page, "#fig-output .matrix-cell-vBorder", rows * (cols + 1))
         await waitFor(page, "#fig-output .title-text")

         const cell = "#fig-output .matrix-cell"
         await checkCount(page, "#fig-output .matrix-cell[class*='selected']", 0)
         await page.hover(cell)
         await checkAttributeContains(page, cell, "class", "selected-primary-transient")
         await click(page, cell)
         await checkAttributeContains(page, cell, "class", "selected-primary-persistent")
      },
      async page => {
         await waitFor(page, "svg#fig-output")
         await clickToggle(page)
         await waitFor(page, "#fig-input .matrix-cell")
         await checkCount(page, "#fig-input .matrix-cell[class*='selected']", 0)
         await dispatchMouseDown(page, "#fig-output .matrix-cell")
         await checkCountAtLeast(page, "#fig-input .matrix-cell.selected-primary-persistent", 1)
      }
   ])

   await testURL("energy-scatter", [
      async page => {
         await waitFor(page, "svg")
         const point = "#fig .scatterplot-point"
         await waitFor(page, point)
         await checkCount(page, point, 10)
         await checkAttribute(page, point, "r", "2.0")
         await waitFor(page, "#fig .title-text")
      },
      async page => {
         await waitFor(page, "svg")
         await clickToggle(page)

         const point = "#fig .scatterplot-point"
         await waitFor(page, point)
         await checkCount(page, "#fig .scatterplot-point[class*='selected']", 0)
         await page.hover(point)
         await checkAttributeContains(page, point, "class", "selected-primary-transient")
         await click(page, point)
         await checkAttributeContains(page, point, "class", "selected-primary-persistent")
         await checkAttribute(page, point, "r", "3.2")

         const caption = "div#fig-input-renewables > div.table-caption"
         await checkTextContent(page, caption, "renewables (40 of 240 × 5 of 5)")
      },
      async page => {
         await waitFor(page, "svg")
         const point = "#fig .scatterplot-point"
         await waitFor(page, point)
         await dispatchMouseDown(page, point, 2)
         await checkCount(page, "#fig .scatterplot-point.selected-primary-persistent", 0)
      }
   ])

   await testURL("methane", [
      async page => {
         await waitFor(page, "fluid-figure#fig svg:nth-of-type(1)")
         await clickToggle(page)
         await waitFor(page, "#fig-input table")
      }
   ])

   await testURL("moving-average", [
      async page => await waitFor(page, "#fig .linechart-point")
   ])

   await testURL("non-renewables", [
      async page => await waitFor(page, "#fig-output > svg:nth-of-type(1)"),
      async page => await waitFor(page, "#fig-output > svg:nth-of-type(2)"),
   ])

   await testURL("renewables-linked", [
      async page => {
         const barChart = "#fig-output > :nth-child(1)"
         const lineChart = "#fig-output > :nth-child(2)"

         await waitFor(page, barChart)
         await waitFor(page, lineChart)
         await waitFor(page, `${lineChart} g.x-axis`)

         const point = `${lineChart} circle.linechart-point`
         await waitFor(page, point)
         await checkAttribute(page, point, "r", "2.0")

         await clickToggle(page)

         const bar = `${barChart} rect.bar`
         await waitFor(page, bar)
         await click(page, bar)
         await checkAttribute(page, bar, "fill", "#57a157")

         const selectedCell = "#fig-input .table-cell.selected-primary-persistent"
         await waitFor(page, selectedCell)
         await checkComputedStyle(page, selectedCell, "backgroundColor", "rgb(147, 233, 190)")
      }
   ])

   await testURL("scigen-1805.02474v1-10", [
      async page => await waitFor(page, "div#fig-output")
   ])
}
