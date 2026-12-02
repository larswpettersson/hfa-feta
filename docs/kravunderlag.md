# hfa-feta – sammanfattning och kravunderlag

> Källa: dokumentet *hfa-feta – sammanfattning och kravunderlag* (Claude Docs, 2026-12-02). Den här filen är repots kopia; ändringar i kraven görs här.

hfa-feta (Fault and Event Tree Analysis) är ett fristående verktyg för orsak-konsekvensdiagram i serien human factors-verktyg (hfa-hta, Bowtie, STPA). Det ansluts till HFA Hub när Bowtie-länkningen är på plats.

## Modellsyn och avgränsning

hfa-feta gör inte anspråk på att förklara hur olyckor uppstår; för det systemiska perspektivet – hur styrning och återkoppling i ett system kan brista – är metoder som STPA bättre lämpade. hfa-feta är ett verktyg för att göra en avgränsad del av systemet granskningsbar och vid behov kvantifierbar, i linje med vad standarder som IEC 61508 och CSM RA efterfrågar.

Modellen är inte en händelsekedja. Logikgrindar beskriver samverkan och kombinationer utan påtvingad ordning, konsekvenssidan byggs med samma öppna logik, och delade barriärer och upprepade händelser gör modellen till ett nät snarare än ett träd. Via HFA Hub kan osäkra styråtgärder från STPA bli händelser i hfa-feta, så att det systemiska och det granskningsbara perspektivet kompletterar varandra.

## Förhållande till Bowtie och Trafikverkets språk

- Bowtie är ansiktet utåt och används för kommunikation, i linje med styrande dokument.
- hfa-feta är en fördjupning av samma Bowtie när det behövs, t.ex. för designmål enligt CSM RA eller RARA-kvantifiering.
- Orsak-konsekvensdiagram finns i IEC 61508; Bowtie gör det inte. Föreslagen formulering: "Bowtie, vid behov fördjupad med orsak-konsekvensdiagram enligt IEC 61508".

| Bowtie | hfa-feta |
|---|---|
| Orsak | Grundhändelse eller outvecklad händelse |
| Barriär | Händelse "barriären X fallerar" under OCH-grind |
| Topphändelse | Topphändelse |
| Konsekvens | Konsekvens (speglad logik) |

## Designbeslut

- **Grindar:** OCH, ELLER samt överföringstrianglar. K-av-N väljs bort för att hålla det enkelt.
- **Händelser:** rektangel för mellanhändelser, rektangel med liten cirkel under för grundhändelser, romb för outvecklade händelser, hus för normalt gällande tillstånd (fungerar som strömbrytare in i en grind). Följer IEC 61025 för igenkänning.
- **Konsekvenssidan:** inget klassiskt händelseträd. Samma grindar, speglade, utan påtvingad ordning.
- **Orientering:** lodrät eller liggande som ren visningsinställning, ej sparad i modellen. Liggande läge mappar mot Bowtie, med orsaker på samma sida. Symboler roteras, text är alltid vågrät.
- **Barriärer:** ingen egen barriärnod. Konvention att formulera händelsen "barriären X fallerar"; AI-panelens systemprompt stöttar formuleringen. Länk till barriär i det delade biblioteket läggs som metadata.
- **Hörn på händelserutor:** ID uppe till vänster (som Bowtie), länkindikator nere till vänster, upprepad händelse nere till höger (ikon plus antal förekomster).
- **Status:** länkade händelser får barriärens statusfärg som fyllnad (implementerad, delvis, ej implementerad, okänd); olänkade är neutrala.
- **Länkar:** pekar på barriären i biblioteket, inte på ett diagram, och visas åt båda håll. Vänsterklick på länkikonen öppnar en popover med alla förekomster (direkt hopp om bara en); högerklick ger kontextmeny med "Visa länkar".
- **Upprepade händelser:** samma UID överallt så att beräkningar inte räknar dem som oberoende. Textändring ger samma varning som delade barriärer i Bowtie.
- **Kvantifiering:** valfritt lager. Kvalitativt som standard; felsannolikheter för mänskliga handlingar kan hämtas från RARA kopplat till HTA (jfr RSSB T270).
- **Struktur i Penpot:** delade delar (statusfärger, hörnikoner, popover) i HFA Design System; grindar och händelsesymboler i ett eget bibliotek i projektet HFA Feta.
- **Filformat:** egen JSON internt, möjlig export till Open-PSA MEF. Mermaid kan vara ett exportformat för visning.

## Referenser att verifiera

- IEC 61025 – Fault tree analysis (symboler för grindar och händelser).
- IEC 61508-7 – tekniker, bl.a. orsak-konsekvensdiagram.
- Kommissionens förordning (EU) 402/2013 (CSM RA) med ändring (EU) 2015/1136, harmoniserade designmål, samt ERA:s vägledning.
- NRC, Fault Tree Handbook (NUREG-0492), 1981.
- RSSB T270 – RARA.
- Open-PSA Model Exchange Format.
- Hollnagel, E. (2004). Barriers and Accident Prevention.
- Sklet, S. (2006). Safety barriers: Definition, classification, and performance. Journal of Loss Prevention in the Process Industries.
- Aven, T., Sklet, S., Vinnem, J.E. (2006). BORA – Barrier and operational risk analysis.
- Leveson, N. (2011). Engineering a Safer World (STAMP/STPA).
- Tinker, M.A. – läsbarhet av roterad text (1950-talet).
- Imhof, E. (1975). Positioning names on maps.
