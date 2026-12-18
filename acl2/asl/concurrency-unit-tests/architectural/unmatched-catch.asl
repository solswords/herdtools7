type Signal of exception {payload: bits(8)};
type Other of exception {payload: bits(8)};

func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    let x = read_memory{8}(addr);
    try
        try
            write_memory{8}(addr, x);
            throw Signal { payload = x };
        catch
            when Other => assert FALSE;
        end;
    catch
        when e: Signal => write_memory{8}(addr, e.payload);
    end;
    return 0;
end;
