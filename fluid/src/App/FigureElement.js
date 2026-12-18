"use strict"

export function defineElement (name) {
   return connected => () => {
      customElements.define(name, class extends HTMLElement {
         connectedCallback () {
            connected(this)()
         }
      })
   }
}
