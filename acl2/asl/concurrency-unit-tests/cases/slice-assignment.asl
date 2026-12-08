func main() => integer
begin
    var word = '10100101';
    let offset = 2;
    let replacement = '11';
    word[offset+:2] = replacement;
    let selected = word[offset+:2];
    return UInt(selected);
end;
