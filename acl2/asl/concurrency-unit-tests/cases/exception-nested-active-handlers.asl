type Signal of exception {payload: integer};

func main() => integer
begin
    try
        throw Signal {payload = 7};
    catch
        when outer: Signal =>
            try
                throw Signal {payload = 3};
            catch
                when inner: Signal => assert inner.payload == 3;
            end;
            throw outer;
    end;
end;
